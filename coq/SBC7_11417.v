(* SBC7_11417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11417_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1LE_1RF1LC_0RB0RG_0RA0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11417_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RE_1RG1LC_---1LB_0RA1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11417_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RE_1RG1LC_---1LB_0RA1RC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11417_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RG_1RF1LE_0LD0LF_0RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11417_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RG_1RF1LE_0RF0LF_0RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11417_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1LA_1RE0RC_0RF0RB_1LE0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11417_06 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1RA_1RE0RG_0LB0RA_1LB1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11417_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1RA_1RE0RG_1LB0RA_1LB1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11417_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1RG_1RE0RE_0LB0RA_1LB1LF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11417_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA---_0RE1RE_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11417_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA---_0RG1LE_0RA1LA_1RE1LG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11417_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0LA_0RG1RE_1LB---_1LB0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11417_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RC_0LB1LE_---0LF_1LG0RB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RA0LC_0RB1RE_---0RF_1RG0LB_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11417_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_---0RE_0RC1RF_1LB1LF_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11417_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD---_0RG0RE_0RA1LA_1RE1LG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
