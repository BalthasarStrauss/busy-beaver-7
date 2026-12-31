(* SBC7_16358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LE_1RC1RG_0RG0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16358_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LF_1RC---_0RG1RC_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD0RG_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16358_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RD_0LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16358_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16358_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
