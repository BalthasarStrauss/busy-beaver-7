(* SBC7_15077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15077_00 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD1RE_0LE0RG_1LA0RF_1LD0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_0LD1LE_0RE0LG_1RA0LF_1RD0RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15077_01 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD1RE_0LE0RG_1LA0RF_1LD0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_0LD1LE_0RE0LG_1RA0LF_1RD0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15077_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD1RG_0LE0LC_1LA1RC_---1LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15077_03 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RA_1RB0LE_1RF1LE_0LA0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15077_04 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RG_1LE0RF_1LA0LF_0RB0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15077_05 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD1RG_1LE0RF_1LA0LF_0RB0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_15077_06 : ~halts (TM_from_str "1RB0RF_1RC0RC_0RD0RA_0LE1RA_0LA0LG_1LG---_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15077_07 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LE_1RA1RC_0LC0LF_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15077_08 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0LA_0RG1LE_1RG0LA_1LC---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15077_09 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0LC_1LE1LC_1RA1RG_0RA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15077_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD---_1LE1RG_1LA0RF_0RD0LD_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15077_11 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD1LG_1LE0LG_1RF0LB_1RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15077_12 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD---_1RE1LD_1RA0LF_0RB1LG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15077_13 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0RA_1LE1RG_0LA1LA_0LB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15077_14 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0LA_0LE0RA_0RG1LC_1LD---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
