(* SBC7_14576.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14576) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14576_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14576_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14576_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14576_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14576_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14576_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0RG0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0LG0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14576_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0RA_0LE0RG_1RF0LG_1RC---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14576_07 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0RA_0LE1RB_1RF0LG_1RC---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14576_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14576_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LE1LD_1RA---_0RF0LG_1LD0RG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_14576_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1LE0LF_1RA0LC_1LG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA1RD_1RE0RF_1LA0RC_1RG1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14576_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RG_0RG0RA_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14576_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LD_0LE0LG_1RF1LB_0RA1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RD_0RE0RG_1LF1RB_0LA1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14576_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE0RD_---1LB_1RA1RF_0RG0RA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14576_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RB0LD_1LE---_1RB0LG_0RE0LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
