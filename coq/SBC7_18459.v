(* SBC7_18459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE0RG_1LF0RB_0LA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE1LC_0RF1LB_1LC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18459_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LB_0RF1LE_0LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18459_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LG_0RF1LE_0LA1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0RG_1RF0LB_0RC---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_05 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA0RE_1RE0LB_0RF1LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC0LF_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC0LF_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC0RF_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18459_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LB_0RC1LF_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18459_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0LE1LC_1RF0LB_0RG---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18459_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0RG0LE_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
