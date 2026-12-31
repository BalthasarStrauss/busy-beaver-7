(* SBC7_13777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RD_0RF1RE_0LC0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RD_0RF1RE_0LC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RD_0RF1RE_0LC0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RE_0RF1RE_0LC0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RE_0RF1RE_0LC0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RE_0RF1RE_1LE0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_1LE1RE_0RF1RA_0LC0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF0LE_0RB---_1LA1LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF1RE_1LA---_1RD1LA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF1RE_1LA---_1RD1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13777_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0RC1RE_0LF---_0RG0LF_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13777_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LB_0RF0LE_1RC0LB_0LA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13777_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LB_0RF0LE_1RC0LE_0LA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13777_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LD_1LE1RE_0RF0LD_0RD0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13777_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LE_1LF0LE_0RD0LB_1LC---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RE_1RF0RE_0LD0RB_1RC---_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
