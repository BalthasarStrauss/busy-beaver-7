(* SBC7_10175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA0RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA0LB_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA0RB_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_02 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_03 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_05 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RC_0LA1RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LC_0RA1LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RG_0LA0LB_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LG_0RA0RB_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_07 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RG_0LA0LB_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LG_0RA0RB_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RG_0LA0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LG_0RA0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF0RG_0LA1LC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF0LG_0RA1RC_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10175_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_1LE0RF_0LF1RA_0LA0LB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_1RE0LF_0RF1LA_0RA0RB_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_10175_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LF_1RE0RC_1RF0RB_0LA0LC_0LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10175_12 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF---_0LA0LA_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10175_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF---_0LA0LA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10175_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF---_0LA0LG_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
