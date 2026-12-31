(* SBC7_15636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15636_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0RD_1LA1LE_1RD1RF_---0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15636_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0RD_1LA1LE_1RF---_1LA0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15636_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG1LD_1RD0LB_1RF---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15636_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG1RD_---1LE_1RF0RD_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15636_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LF1LD_0RB0RA_1RD0LC_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RF1RD_0LB0LA_1LD0RC_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15636_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_1RA1RC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_1LA1LC_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15636_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_1RA1RC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_1LA1LC_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15636_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_1RA1RC_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_1LA1LC_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15636_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RC0LD_0RE1LA_1RF---_1LA0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15636_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RC0LD_0RE1LA_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15636_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_0RB---_1RG0LF_0RB1LA_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15636_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE1LD_0RE---_1RG0LF_0RB1LA_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15636_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15636_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0LE_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0RE_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15636_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0LE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0RE_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
