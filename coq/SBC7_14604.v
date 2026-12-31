(* SBC7_14604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14604_00 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1LE1RA_0LF1RD_0LG1LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14604_01 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1LE1RA_0LF1RD_1RE0LG_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_14604_02 : ~halts (TM_from_str "1RB0RC_0LA0RC_1LD---_1RD1RE_1LF0RA_0RD0LG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_03 : ~halts (TM_from_str "1RB0RC_0LA0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14604_04 : ~halts (TM_from_str "1RB0RC_0LA0RC_1RD1RE_0LE0RA_1LF1RE_1RB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_05 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_06 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_07 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD0LG_1LE1RF_1LA0RC_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_08 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD1RE_1LE1RF_0LF---_0RG0LC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_09 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14604_10 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD---_0LE0RF_1RF1LG_1RD1RA_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_11 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD1LF_0LE1RF_1RF1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_1RD1RF_0RE1LF_1LF1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14604_12 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD---_1RE0LE_0RF0LG_1LC1RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_13 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD---_1RE0LE_0RF1LC_1LC1RG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14604_14 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD---_1RE0LE_0RF1RC_1LC1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
