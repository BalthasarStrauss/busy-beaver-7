(* SBC7_17190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17190_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1LA_1LE1RC_1LA0RG_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17190_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1LA_1LE1RC_1LA0RG_1RB0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17190_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1LD_0LC0LB_1RA1RG_0RB0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17190_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1RB_1LE1RC_1LA0RG_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17190_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17190_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17190_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB0LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17190_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0RC_0LE1LF_0RB0LC_0RC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0LC_0RE1RF_0LB0RC_0LC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17190_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0RC_1LE0LA_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0LC_1RE0RA_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17190_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_0RE0LD_1RF---_0LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17190_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_0RE1LD_---1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17190_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LB1LD_1RC1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RB1RD_1LC1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17190_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD0LD_0RE0LA_0LC1RA_0RG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17190_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0LG_0LD0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17190_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1RE0LE_0LA0LG_0RB---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE0RD_1LE0RE_0RA0RG_0LB---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
