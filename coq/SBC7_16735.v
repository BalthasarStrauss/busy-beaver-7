(* SBC7_16735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_00 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_01 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_02 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_03 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_04 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_05 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_06 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LA0LF_1LE0RE_1LA0RC_0LG1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LD_1RA0RF_1RE0LE_1RA0LC_0RG1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_07 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD1RF_0LA0RE_0RC0LC_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16735_08 : ~halts (TM_from_str "1RB1RC_0RC0RE_0LD1RA_1RE0LD_1LF0RG_1LB0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16735_09 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1LF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16735_10 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1LF_0RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16735_11 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1LF_0RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16735_12 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16735_13 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1RC_0RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16735_14 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1RC_0RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
