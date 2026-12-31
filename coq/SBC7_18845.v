(* SBC7_18845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18845_00 : ~halts (TM_from_str "1RB0RA_1RC0LC_1RD1LE_0LE0LA_0LB0RF_1LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_18845_01 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1RD_---1LB_1RF1RE_0LG1LA_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD1LD_---1RB_1LF1LE_0RG1RA_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18845_02 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1LE_1LB---_1RA1RF_1RG1LF_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18845_03 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD1LG_1LE---_1RF1LE_1LA0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18845_04 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1LG_0LE---_1RF1LE_1LA0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18845_05 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LC_1LE1RG_1LF0LG_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18845_06 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LC_1LE1RG_1LF1LA_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18845_07 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LC_1LE1RG_1LF1LA_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18845_08 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LC_1LE1RG_1LF1LF_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18845_09 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18845_10 : ~halts (TM_from_str "1RB0RA_1RC0RC_0RD0LE_1LB0RE_0LG1LF_1RA1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18845_11 : ~halts (TM_from_str "1RB0RA_1RC0RC_1RD0LE_0LE1LA_0LG1LF_1RA1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18845_12 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LB0RF_1LE1RG_1LF---_1RA0LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18845_13 : ~halts (TM_from_str "1RB0RA_1RC0RE_0LD0LC_1RE1LC_1LF0LG_1RA0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18845_14 : ~halts (TM_from_str "1RB0RA_1RC0RE_0LD0LC_1RE1LC_1LF1LG_1RA0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.
