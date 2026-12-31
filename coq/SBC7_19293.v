(* SBC7_19293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19293_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1RF1LC_1RD1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1LF1RC_1LD1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19293_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LF_1RB1LC_1LE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RF_1LB1RC_1RE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19293_02 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LF_1RB1LC_1LE0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RF_1LB1RC_1RE0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19293_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LF_1RF1LC_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RF_1LF1RC_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19293_04 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_0RA0RF_---0LG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_0LA0LF_---0RG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19293_05 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0LG_0LE0LE_1RA0LF_1LE1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0RG_0RE0RE_1LA0RF_1RE1RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19293_06 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE1LG_0RF0LD_1LB---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE1RG_0LF0RD_1RB---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19293_07 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE1LG_1RF0LD_1LB---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE1RG_1LF0RD_1RB---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19293_08 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD---_1LE1RG_1LF0LE_0RA0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD---_1RE1LG_1RF0RE_0LA0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_19293_09 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD1RG_1LE---_0RC0LF_1LG1LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD1LG_1RE---_0LC0RF_1RG1RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19293_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RD_0LA---_1RF1LD_0LG0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19293_11 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RD_0LA---_1RF1LD_1LA0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19293_12 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RD_0LA---_1RF1LD_1LA0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19293_13 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RD_0LA---_1RF1LD_1RD0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19293_14 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0LC_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
