(* SBC7_13307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_00 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RE_0RF0LE_0LG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RE_0RG0LF_0LA1RD_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13307_02 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RE_0RG0LF_0LA1RE_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_03 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RE_0RG0LF_0LA1RF_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_04 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RG_1LD0LF_0LA0RB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_05 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE1LB_0RF0LE_0LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13307_06 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LE_1LC0RE_0RF1LA_0LG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13307_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LE_1LE1RB_0RB0LF_0LA1RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13307_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0RC_1LE1RB_0LD0LF_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13307_09 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0RC_1LE1RB_0RB0LF_0LA1RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13307_10 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0RC_1LE1RB_0RE0LF_0LA0RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_11 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1LE_1LE1RB_0LF0RC_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_12 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13307_13 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1LD_1RE0LG_---0RF_1RG1LG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA1RD_1LE0RG_---0LF_1LG1RG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13307_14 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF0LD_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
