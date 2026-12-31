(* SBC7_16354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16354_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RD1RG_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RD1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RD1RG_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16354_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG0LG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16354_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG1RC_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_1LG1RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_1LG1RC_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16354_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_1RF0LG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16354_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_1RG1RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
