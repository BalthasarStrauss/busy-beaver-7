(* SBC7_6941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6941_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LD_0RA0LC_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RD_0LA0RC_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6941_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LD_1RB0LC_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RD_1LB0RC_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6941_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LG_0RA0LC_0LF0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RG_0LA0RC_0RF0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6941_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LG_1RB0LC_0LF0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RG_1LB0RC_0RF0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6941_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RF_1LE0LG_1RB0LC_0LF0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LF_1RE0RG_1LB0RC_0RF0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_6941_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RG_0RE0LC_0LC1RF_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6941_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_0RE1RD_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD---_0LE1LD_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6941_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LD0LE_0LF1RF_0RG1RD_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6941_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0LF_0RB0LF_0LG1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6941_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD0LE_1RA0RF_1LC1LD_1RG---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6941_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LF_1LE0LG_1LC0LE_0RA0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD1RF_1RE0RG_1RC0RE_0LA0RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6941_11 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RD1RE_0RF0RG_0RB0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6941_12 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RD1RE_0RF0RG_0RB0LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6941_13 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LF0RD_0LB0RE_1LF---_0RG0LD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1RC_0RF0LD_0RB0LE_1RF---_0LG0RD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6941_14 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LF0RD_0LB0RE_1RF---_0RG0LD_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1RC_0RF0LD_0RB0LE_1LF---_0LG0RD_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
