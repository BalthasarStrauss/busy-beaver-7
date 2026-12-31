(* SBC7_16508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16508_00 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_1RE0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_1LE0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16508_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_1RE0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_1LE0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_02 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RG_1LE0RB_1RC1LF_0RB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16508_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD1LA_1LC0RE_1RF---_1RB0LA_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD1RA_1RC0LE_1LF---_1LB0RA_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16508_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_0LE0RA_1LF---_0LA0RB_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_0RE0LA_1RF---_0RA0LB_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RF_0LA0RE_1LF---_0LA0RD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LF_0RA0LE_1RF---_0RA0LD_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RF_0LA0RE_1LF---_0LA1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LF_0RA0LE_1RF---_0RA1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16508_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RG_0LB0RE_1LF---_0LA0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LG_0RB0LE_1RF---_0RA0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16508_08 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RG_0LB0RE_1LF---_0LA0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LG_0RB0LE_1RF---_0RA0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD---_0LE0RA_1RG1LF_0LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD---_0RE0LA_1LG1RF_0RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RA_0LE---_1RG1LF_0LB1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LA_0RE---_1LG1RF_0RB1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16508_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16508_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RD_0RE0RD_0LF1LF_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LD_0LE0LD_0RF1RF_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16508_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RD_0RE0RF_0LF1LF_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LD_0LE0LF_0RF1RF_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16508_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RD_0RE0RF_0LF1LF_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LD_0LE0LF_0RF1RF_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
