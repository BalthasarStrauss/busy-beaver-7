(* SBC7_13564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LF0RG_0RB0LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LF1RG_0RB0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RD_1LA1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA0LF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA0RG_0RB0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13564_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA0RG_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA1LG_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13564_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1RC1LD_0LF1LC_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13564_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_0LA1LD_1RG0RF_0LE0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LD_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13564_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF1LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13564_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF1RB_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13564_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF1RG_0RB0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13564_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RF_0RB0LE_1LA0RD_0RG---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.
