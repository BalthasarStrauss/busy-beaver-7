(* SBC7_19630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RD0LE_1LA0RF_0RB1LA_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RD0LE_1LA0RF_0RB1LA_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RD0LE_1LA0RF_0RB1LA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RG0LE_1LA0RF_0RB1LA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_1RG0LE_1LA0RF_0RB1LA_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19630_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0LA_0LE0RA_1LF---_1RD1LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19630_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1RE1LF_0LD1LB_1RG1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19630_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1RE1LF_0LD1RC_1RG1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19630_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1RE1LF_1LD1LB_1RG1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19630_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1RE1LF_1LD1RC_1RG1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19630_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RF_1LE1RE_1RC0LA_1LD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19630_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RF_1LE1RE_1RC0LA_1LD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19630_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD1LD_1RE0LF_1LF0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
