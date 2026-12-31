(* SBC7_18864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18864_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_0RD0LA_1LA1RF_---0LF_1RC0LG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_01 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_0RB0LB_0LF0RA_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18864_02 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_1LA---_0LF0LA_0RA0LG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18864_03 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_1LE---_0LF0LA_0RA0LG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_04 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_1RB0RA_---0LF_1RG0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_05 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD1RF_0LB1LB_0LF---_0RG0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD1RF_0LB1LB_0LF0RA_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18864_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD1LE_1LB1RG_0LF---_0LG0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18864_08 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD1LE_1LE1RG_0LF---_0LG0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_09 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE0LG_1RA0LB_1RC1LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_10 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RG_0RD0LE_1LF---_1RC1LD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RG_0RD0LE_1LF---_1RC1LD_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RG_0RD0LE_1LF---_1RC1LD_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_13 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE---_1RB0LB_0LG0RA_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18864_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE0RG_1RB1LD_---0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
