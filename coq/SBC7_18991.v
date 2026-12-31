(* SBC7_18991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18991_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RF1RD_0LE---_0RG0LF_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18991_01 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD0RD_0LE1RA_1LF1RG_0LC1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18991_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18991_03 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1LD_0RA---_1LA0RF_0LG0LF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RF1RD_0LA---_1RA0LF_0RG0RF_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18991_04 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB0RG_1RF0RE_1RG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18991_05 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RE_1RF1RG_1LD---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18991_06 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LD1LC_1LA1LE_0RF0LA_0LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18991_07 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LF1RD_1LA1LG_1LC0RD_1RD1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0RF1LD_1RA1RG_1RC0LD_1LD1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18991_08 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LF1LD_1RE1RA_1RB1LB_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18991_09 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RF1LD_0LE0LG_1LB---_0RG0RF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18991_10 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RF1LD_0LE1LB_1LB---_0RG0RF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_18991_11 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LA1LD_0LE1RA_1LB0RG_0RD0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18991_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LA1LD_1RE1RA_1RB1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18991_13 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LA1LD_1RE1RA_1RB1LB_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_18991_14 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RF1LD_0LE1RA_1LB0LG_0RD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
