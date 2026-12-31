(* SBC7_16527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16527_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RE_1LE0RB_1LF1LE_0LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LE_1RE0LB_1RF1RE_0RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_0RE0LF_1LC---_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1RE0LA_0LF---_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_03 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1RE0LF_0LD---_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1RE0LF_0LF---_0RC1LG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_05 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1RE0LF_1LF---_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16527_06 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1RE1LF_1LF---_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16527_07 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0LA_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD0RA_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16527_08 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0LA_1LE0LA_1LF1LA_1RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD0RA_1RE0RA_1RF1RA_1LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16527_09 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA1LD_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16527_10 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1LC_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1RC_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16527_11 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LA0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RA0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16527_12 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LA1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RA1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16527_13 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16527_14 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1RE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1LE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
