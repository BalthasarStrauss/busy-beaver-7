(* SBC7_19778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19778_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RA0LC_---1RF_0LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19778_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1RC_0RG1RA_1LB1LF_1LE0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1LC_0LG1LA_1RB1RF_1RE0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19778_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1RC_1LA1RA_1LB1LF_1LE0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1LC_1RA1LA_1RB1RF_1RE0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LF_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LF_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LF_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LG_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LG_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_1RG0RA_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_1LG0LA_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LF_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19778_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
