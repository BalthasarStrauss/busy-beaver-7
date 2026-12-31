(* SBC7_13505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13505_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_1RF0RG_0LE---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13505_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_1RF0RG_1LG---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13505_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_1RF0RG_1LG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13505_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_0RB0RG_1RF0RA_0LE1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13505_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RE_1LA0LF_0LE0RA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1LE_1RA0RF_0RE0LA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13505_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1RB_0LD1LA_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13505_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1RB_0LD1LA_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13505_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LE_0RE0LB_0RF---_0RG1LD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RE_0LE0RB_0LF---_0LG1RD_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13505_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_1LE0LB_1LB1RE_0RE1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_1RE0RB_1RB1LE_0LE1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13505_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_1LE0LB_1LB1RE_0RE1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_1RE0RB_1RB1LE_0LE1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13505_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_1RD1RE_0LB0RG_1RA---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13505_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_1RE1RF_1RB---_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13505_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LG_1LE0LB_1LB1RE_0RE1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RG_1RE0RB_1RB1LE_0LE1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13505_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LG_1LE0LB_1RB0RG_1RA0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_13505_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1RB_0LE1LA_1RF1RG_0RC0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.
