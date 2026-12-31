(* SBC7_20159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20159_00 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0LF_1LA0RD_0LG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20159_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0LF_1LA0RD_0LG---_1LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20159_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_0RF0LF_1RG0LB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20159_03 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_0RF0LF_1RG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_20159_04 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1LG0LF_0RB0LB_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20159_05 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1RA0LF_0LG0LB_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20159_06 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1RA0LF_0LG0LB_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_20159_07 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1RG0LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20159_08 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1RG0LB_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20159_09 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_1RC0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20159_10 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20159_11 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LG_0LF---_1LC1LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20159_12 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LG_0RF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20159_13 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LG_1LF---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20159_14 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LG_1LF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
