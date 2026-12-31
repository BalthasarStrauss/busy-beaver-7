(* SBC7_13552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13552_00 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RG_1LB1RE_1RF1LA_1LA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LG_1RB1LE_1LF1RA_1RA0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13552_01 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD1LF_1RF1LE_1LG0RC_0RE---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD1RF_1LF1RE_1RG0LC_0LE---_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13552_02 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD---_1LE1RF_0LF1RB_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_05 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_06 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_07 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RG_1RG1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_08 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RG_1RG1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_09 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RB_1LD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_10 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RB_1RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RB_1RG1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RB_1RG1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_13 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RB_1RG1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13552_14 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LE_1LE1RF_0LB0RG_1LD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
