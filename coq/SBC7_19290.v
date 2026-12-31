(* SBC7_19290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19290_00 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RB1LD_1RA0LF_1RD0RF_0LG1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19290_01 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RB1LD_1RA0LG_1RD0RF_0LD1LC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19290_02 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RF1LD_1RA0LG_1RD0RF_0LD1RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19290_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LB1LD_1RA0LG_1RD0RF_0LD1RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19290_04 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LF1RD_1RE0LG_0RC---_0LD0RF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19290_05 : ~halts (TM_from_str "1RB1LA_0LC1RG_1RA0LD_0RE1LC_1RF0RF_1RC1RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19290_06 : ~halts (TM_from_str "1RB1LA_0LC1RG_1RA0LD_0RE1LC_1RF1LB_1RC1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_07 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LB1RD_1RE0RA_0LF0RG_0LA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_08 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LD1RE_0RC---_1RF0RA_0LG0RD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_09 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0LB_1RE0RA_0LF0RG_0LA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_10 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0LG_1RE0RA_0LF0RG_0LA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_11 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0RG_1RE0RA_0LF0RB_0LA1LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19290_12 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE0RA_0LF0RB_0LA1LF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19290_13 : ~halts (TM_from_str "1RB1LA_0RC0LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19290_14 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0LA_1RE1LA_1LA1RF_0RD0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
