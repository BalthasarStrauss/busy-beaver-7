(* SBC7_15219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_0RD1LE_1LF0RB_1RF1RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1LF1LE_0RB0RB_1RF1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1LF1LE_0RB0RB_1RF1RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1LF1LE_0RB0RB_1RF1RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1LF1LE_1LF0RB_1RF1RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15219_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1LF1LE_1RD0RB_1RF1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15219_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15219_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15219_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_---0LB_1RG0RA_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15219_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_0LB0RC_0RD0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15219_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_0LB0RD_0RD0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15219_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0LE1LD_1RF1RA_1RF1RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15219_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0RE1LD_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15219_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0RG1LE_0LF1LE_1RF1RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15219_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RE1LD_0LA1RF_1RA1LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
