(* SBC7_13375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13375_00 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD1RE_1RC0LB_0RF1LA_1LC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD1LE_1LC0RB_0LF1RA_1RC1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13375_01 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LG_0RE---_0RF0LC_1LA0RC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1LD0RG_0LE---_0LF0RC_1RA0LC_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_13375_02 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_1RE---_0RF1RA_1LB1RC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_03 : ~halts (TM_from_str "1RB0LC_0LA1RA_1RD1LB_0RE---_0RF0RD_1LB1RG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_04 : ~halts (TM_from_str "1RB0LC_0LA1RA_1RD1LB_0RE---_0RF0RD_1RG1RC_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_05 : ~halts (TM_from_str "1RB0LC_0LA1RA_1RD1RG_0RE0LF_0RF0RD_1LB1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13375_06 : ~halts (TM_from_str "1RB0LC_0LA1RB_1LD0RC_1LE---_1LF0RG_1RB0LF_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LB_1RD0LC_1RE---_1RF0LG_1LB0RF_1LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13375_07 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD0RG_0RE0RF_1LC0RD_1LB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_08 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE---_0RF0RD_1LB1RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_09 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE---_0RF0RD_1LB1RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_10 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE---_0RF0RD_1RG1RC_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13375_11 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE---_0RF0RD_1RG1RC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13375_12 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE0RF_1LC0RG_1LB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13375_13 : ~halts (TM_from_str "1RB0LC_0LA1RC_1LD1LE_0RC0LB_1LA0RF_1RE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_1RD1RE_0LC0RB_1RA0LF_1LE1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13375_14 : ~halts (TM_from_str "1RB0LC_0LA1RC_1LD1LE_1LA0LB_1LA0RF_1RE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_1RD1RE_1RA0RB_1RA0LF_1LE1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
