(* SBC7_15321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_15321_00 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RD_1RE0RB_0LA1LG_1RB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15321_01 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15321_02 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LD_0LF0RE_1LC---_1LG1LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD0RD_0RF0LE_1RC---_1RG1RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_15321_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LG_0LB0LE_0LF0LE_1LG---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RG_0RB0RE_0RF0RE_1RG---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_04 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15321_05 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LA0LD_1RE0LF_1RB0RF_1RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_1RA0RD_1LE0RF_1LB0LF_1LG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RF_0LA1RE_0LD0RB_0RE0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RF_0LA1RE_0LD0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RF_0LA1RE_0LD0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RF_0LA1RE_1LG0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15321_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_0RG0LA_0RC0RF_1RD0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15321_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0LD0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0LD0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0LD0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15321_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0LG0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
