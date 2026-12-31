(* SBC7_12612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_00 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC0RB_---0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_01 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0RB_0LF---_0LB0LB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_02 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_03 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_0LB0RE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12612_04 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD1LG_1LE---_0LG1RF_0RC0RD_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_05 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RE_0LE1LA_0RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12612_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE1LG_0LC1LE_0RF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE1RG_0RC1RE_0LF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB0RE_0LG0RF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB0LE_0RG0LF_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12612_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RD0LC_0LB1LA_1LA1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12612_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC1RB_1LF1RG_---1RE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12612_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LG0LD_1RE1LC_1LA1LE_1RC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12612_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1LE---_0RB1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=000 d1a=011 *)
Lemma sbc7_12612_12 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0LE_0RE1RA_0LF0LG_1LF1RC_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [1;1] [0] [1;0;0] [0;0;0] [1;1;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12612_13 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1RF0LA_0LF---_1LG1RA_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12612_14 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LE_1RA1RC_0RA1LF_0RC0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
