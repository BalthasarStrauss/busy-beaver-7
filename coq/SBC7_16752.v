(* SBC7_16752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16752_00 : ~halts (TM_from_str "1RB1RC_1LA0LB_0RF0RD_0LE0RA_1LF---_1RA0LG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_01 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RD1RD_0LE0RG_1RG1LF_0LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_16752_02 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RF1LD_0LE0LD_1LF1LG_1RA0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RC_0LF1RD_0RE0RD_1RF1RG_1LA0LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [0] [1] [1;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16752_03 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RG1RD_1LE---_1RA0LF_0RE1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16752_04 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1RD_0LE---_0RA1LF_0LC0LE_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16752_05 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1RD_0LE---_0RA1LF_0LC0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16752_06 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RG0LD_0RF1LE_1RF0LB_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_07 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RG1LB_1RE0LA_0RF0LE_1LA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_08 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RF0RB_---1LE_0LC0LF_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_09 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RF0RB_---1LE_0LC0LF_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_10 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RF0RB_---1LE_0LC0LF_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_11 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RF0RB_---1LE_0LC0RF_0RA1LG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16752_12 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RG0RB_---1LE_0LC0LF_0RA0RB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16752_13 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RG0RB_---1LE_0LC0LF_0RA0RF_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16752_14 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RG0RB_---1LE_0LC0LF_0RA1LE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
