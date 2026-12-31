(* SBC7_15320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15320_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RB_1RE0RF_1RF0LF_1LD1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D F [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15320_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RB_1RE0RG_1RF0LG_0LA---_1LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15320_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LF_1RG0LE_1LC1LF_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RF_1LG0RE_1RC1RF_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LA_1LC---_1RF0LC_0RC0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_0LA---_1RC1LD_0RG0LC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_0LA0RG_1RC1LD_1RE0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_0LA1LG_1RC1LD_0RD0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LA---_1RC1LF_0LA0RB_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LA---_1RC1LF_0LA0RE_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15320_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LA1LF_0LF1LD_0RB---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_15320_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LF_0LE0LD_1LF---_0RA1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RF_0RE0RD_1RF---_0LA1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_15320_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LG_0LE0LD_1LF---_0RA1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RG_0RE0RD_1RF---_0LA1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15320_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_0LD0LG_0LA0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1;1;1] [0] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15320_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_0LD0LG_0LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1;1;1] [0] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_15320_14 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_0LD0RG_1LD0LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
