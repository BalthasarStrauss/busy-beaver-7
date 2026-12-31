(* SBC7_10265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_00 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_0RE0RE_1LF---_0RB0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_01 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_0RE0RE_1LF---_0RB1LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_02 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_0RE1LA_1LF---_0RB0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_03 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_0RE1LG_1LF---_0RB0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10265_04 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_0RE1RG_1LF---_0RB0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_05 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RA_1RE0LA_0LF---_0RB1LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10265_06 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RB_0RE0LF_1LF0LB_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1LD1LB_0LE0RF_1RF0RB_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_07 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD1RB_0RE0LF_1LF1RD_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1LD1LB_0LE0RF_1RF1LD_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10265_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0LE_1LE---_1LG1LF_0LG0LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_0RD0RE_1RE---_1RG1RF_0RG0RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0LE_1LB0RG_1LF0RC_1RD1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_10 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD---_0RE0LB_1LF1RD_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD---_0LE0RB_1RF1LD_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10265_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD---_0RE0LB_1LF1RD_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD---_0LE0RB_1RF1LD_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10265_12 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RA_1LE1LA_0LF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LA_1RE1RA_0RF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10265_13 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RA_1LE1LA_0LF0LD_1LB0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LA_1RE1RA_0RF0RD_1RB0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10265_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
