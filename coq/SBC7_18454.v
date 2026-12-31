(* SBC7_18454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_0RE1LF_1LF1LF_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_18454_01 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RE_1LE0RA_1RC0LF_0LG0LD_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18454_02 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE0RA_0LA0LE_1RG1RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;0;1] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18454_03 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE0RA_0LA0LE_1RG1RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18454_04 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE0RA_0LA0LE_1RG1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18454_05 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE0RA_0LA0LE_1RG1RA_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;0;1] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18454_06 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RA_0RE0RC_1RF0LG_1LE1RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_07 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RG_0RE1LF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_08 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RA_1RE0LD_1LF0RF_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_09 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RA_1RE0LD_1LF0RG_---0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_10 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RA_1RE0LG_1LF0RF_0RB0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_11 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RG_0RE1LF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_12 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD1RA_0RE0LD_1LF---_0LA0RG_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_13 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD1RA_1RE0LD_1LE0LA_---0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18454_14 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD1RA_1RE0LD_1LE0LA_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
