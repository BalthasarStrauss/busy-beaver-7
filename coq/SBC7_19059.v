(* SBC7_19059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19059_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LG_1LB---_1LF1LB_1RG0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_01 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RD_1LA0LG_1RD1LF_0LB0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RG_1LA0LF_1RD1LF_0LB0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19059_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RG_1LB---_1LB0LF_0RG1RD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19059_04 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RG_1LB---_1LB0LF_0RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19059_05 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1LF_1RE1RA_1LB0RD_0LG1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_1LA0LF_1RD1LF_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19059_07 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LE_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19059_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LE_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19059_09 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LE_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_10 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RF_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_11 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19059_13 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19059_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1RG_1LE---_0RB0RG_1LB1LF_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
