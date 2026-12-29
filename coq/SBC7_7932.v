(* SBC7_7932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7932_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RG_1RE1RF_1RA1LF_0RG0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7932_01 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LG_1LE1RF_0LA0LB_0RD1LC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RG_1RE1LF_0RA0RB_0LD1RC_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7932_02 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_0LA0LD_0RF0RC_1RA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7932_03 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_0LA0LD_0RF0RC_1RA1RG_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7932_04 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_0LA0LD_0RF0RC_1RA1RG_1LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_7932_05 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LE_0LA1LB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RE_0RA1RB_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_7932_06 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LF_0LA1LB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RF_0RA1RB_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_7932_07 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LF_0LA1LB_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RF_0RA1RB_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_7932_08 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0RG0LF_0LA1RB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0LG0RF_0RA1LB_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7932_09 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1LE_0LA1LD_0RF0RE_1RA1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7932_10 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1LE_0LA1LD_0RF0RE_1RA1RG_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7932_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1LG_0RE0LF_1LF0RF_0LC0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1RG_0LE0RF_1RF0LF_0RC0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_7932_12 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RC_0LE1LA_1RB0LF_1LG0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_7932_13 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RC_0LE1LA_1RB0LF_1LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_7932_14 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RC_0LE1LA_1RB0LF_1LG0RE_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LE_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
