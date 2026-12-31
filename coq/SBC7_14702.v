(* SBC7_14702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_00 : ~halts (TM_from_str "1RB0RC_1RC0RD_1RD1LG_1LE0LG_1RF0LB_1RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14702_01 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LC_1LE1RG_0LF---_1RC1LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14702_02 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LC_1LE1RG_0LF---_1RC1LC_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14702_03 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LC_1LE1RG_0LF---_1RC1LC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14702_04 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LC_1LE1RG_0LF---_1RC1LC_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_05 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_06 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_07 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0RG_1LE1RB_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_08 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LA0RD_0RE1RF_1LF1RG_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14702_09 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0LC_1LA1LE_1RF0LE_0RA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14702_10 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0LC_1LA1LE_1RF0LE_0RA1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14702_11 : ~halts (TM_from_str "1RB0RC_1RC0RE_1RD1RA_0LE0RG_1LC1LF_1LB0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14702_12 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD0LD_1RA0LE_1LD1RE_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14702_13 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD0LE_1LA0LC_1LF---_1LG0RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD0RE_1RA0RC_1RF---_1RG0LG_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14702_14 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LA_1LE1RG_0LB0LC_0LD---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
