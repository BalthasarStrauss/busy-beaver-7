(* SBC7_5847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_00 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD1RD_1LA1LG_1LC1RF_0RE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_0RD1LD_1RA1RG_1RC1LF_0LE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5847_01 : ~halts (TM_from_str "1RB0RE_0RC0RD_0RD---_0LD1LE_1RF0LG_1RA0RF_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5847_02 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC1RF_0RD0LD_0LG1LF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5847_03 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC1RF_0RD0LD_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5847_04 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC1RF_0RD0LD_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5847_05 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC1RF_0RD0LD_0RC1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5847_06 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RF_1LC0RE_0LA0LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5847_07 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC0RC_0RD0LF_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC0LC_0LD0RF_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_08 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC0RG_---0LF_1LD0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC0LG_---0RF_1RD0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_09 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC0RG_---0LF_1LD0LC_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC0LG_---0RF_1RD0RC_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_10 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC0RG_---0LF_1LD0LC_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC0LG_---0RF_1RD0RC_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_11 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC0RG_---0LF_1LD0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC0LG_---0RF_1RD0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5847_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RE_1LC1RG_---0LF_1LD0LC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LE_1RC1LG_---0RF_1RD0RC_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_5847_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0RA0LE_0LF---_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0LA0RE_0RF---_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_5847_14 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0RG_1LA1LF_0LA0LC_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.
