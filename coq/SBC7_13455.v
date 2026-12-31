(* SBC7_13455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA1RG_1RE0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA1RG_1RG0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RG0LE_1RF0LE_1RB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13455_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RG0LE_1RF0LE_1RB---_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13455_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13455_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LB_0LE1RD_1LF0RA_0RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1RB_0RE1LD_1RF0LA_0LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13455_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LB_0LE1RD_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1RB_0RE1LD_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13455_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LG_1RE1RA_1RB1RF_0RB---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13455_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1RE_1LE1RF_0LF---_0RG0LC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13455_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13455_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1LE1RF_0RD0LG_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13455_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13455_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LB_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
