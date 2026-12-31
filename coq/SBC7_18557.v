(* SBC7_18557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18557_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18557_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18557_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LE_1RE1LG_1LA0LF_1LA1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18557_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LE_1RE1LG_1LA0LF_1LC1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18557_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LF_1RE1LG_1LA0LF_1LA1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18557_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0RE_1RE1RB_0LE1LF_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18557_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1LF_0RE1LG_1LF1RC_0LC0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18557_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0RB_1RE1RG_0RF1LC_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_18557_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0LE_0RF0RG_1LG0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [1] [1] [0;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0LG_0RC0RF_0LC---_0RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RF_0RC0RF_0LC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RF_0RC0RF_0LC0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RG_0RC0RF_0LC---_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RG_0RC0RF_0LC---_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18557_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RG_0RC0RF_0LC---_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
