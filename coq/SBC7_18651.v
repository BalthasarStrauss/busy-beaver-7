(* SBC7_18651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RE0LE_1LD1LF_0RD1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18651_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LA_0RF1RC_0LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18651_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LA_0RF1RE_0LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18651_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RG0LA_0RF1RE_0LC---_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18651_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RD_0RF0LE_1LA0LC_0LA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18651_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RD_0RF0LE_1LA0LC_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18651_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RE_0LE0LA_1RA0LF_1LD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18651_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LA0LA_1LD0LC_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18651_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LA0LA_1LD0LC_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18651_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LA0LA_1LD0LE_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.
