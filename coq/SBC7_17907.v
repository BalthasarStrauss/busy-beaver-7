(* SBC7_17907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_00 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE1RA_1LF0LB_1RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE1LA_1RF0RB_1LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_01 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE1RA_1LF0LB_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE1LA_1RF0RB_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_02 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE1RA_1LF0LB_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE1LA_1RF0RB_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_03 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE1RA_1LF0LB_1RC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE1LA_1RF0RB_1LC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE1RA_1LF0LB_1RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE1LA_1RF0RB_1LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17907_05 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE1RA_1LF0LB_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE1LA_1RF0RB_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17907_06 : ~halts (TM_from_str "1RB0RD_0LC0RC_1RA1LD_1LE1LG_1RF1LB_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_1LA1RD_1RE1RG_1LF1RB_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17907_07 : ~halts (TM_from_str "1RB0RD_0LC1LE_1LD0RB_0RE0LF_1RA1LF_1LG---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RE_1RD0LB_0LE0RF_1LA1RF_1RG---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17907_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_---1LD_1RA0LE_0LA0LG_1LC1RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_---1RD_1LA0RE_0RA0RG_1RC1LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17907_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RE1LD_1LE0LD_1RE0LB_0RG---_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_0LE1RD_1RE0RD_1LE0RB_0LG---_1LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17907_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE1LD_1RA0LE_0LA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RE1RD_1LA0RE_0RA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17907_11 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LG1LD_1RA1LE_0LF0LC_---0LC_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1RG1RD_1LA1RE_0RF0RC_---0RC_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C E [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17907_12 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LD_0LE0LG_1RF0RC_0RC0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RD_0RE0RG_1LF0LC_0LC0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17907_13 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RA_0LE0RA_0LF1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0LA_0RE0LA_0RF1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17907_14 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RA_0LE0RA_0LF1LF_1LG1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0LA_0RE0LA_0RF1RF_1RG1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
