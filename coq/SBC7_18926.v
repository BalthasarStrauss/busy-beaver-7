(* SBC7_18926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18926_00 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_0LG1LE_1LC0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18926_01 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LD_1LE1RG_1LF0LC_1RD0LC_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_02 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18926_03 : ~halts (TM_from_str "1RB0RC_1RC0LB_0LD0RE_---1LB_1RF1LA_1LB0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_04 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_---1RF_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18926_05 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_1RC1RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_06 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_1RC1RF_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_18926_07 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD0RE_---1LB_1RF1RF_1RG0LE_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F E [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_08 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LB1RA_---0RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_09 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LB1RA_---0RF_1RG0RA_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_10 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LB1RA_---0RF_1RG0RA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_11 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LB1RA_---0RF_1RG0RA_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0LD1RG_1RG1LE_1LC1LF_0RA---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RC_0RD1LG_1LG1RE_1RC1RF_0LA---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18926_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0RF_1LE1RB_0LB0LF_0LD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18926_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0RF_1LE1RB_0LB0LG_0LD---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
