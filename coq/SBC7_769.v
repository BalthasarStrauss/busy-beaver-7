(* SBC7_769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_769_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE0RC_1LF0RF_0LB0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE0LC_1RF0LF_0RB0RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_0RD1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_0LD1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_0RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_0LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_0RE1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_0LE1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_0RE1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_0LE1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_1RD1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_1LD1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_1RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_1LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_1RE1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_1LE1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_769_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_1RE1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_1LE1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_769_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1RD0LE_1LF1LE_0LB1LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1LD0RE_1RF1RE_0RB1RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_769_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1RD_0LB1LE_1RC0LF_1LD1LF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1LD_0RB1RE_1LC0RF_1RD1RF_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_769_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1RD_0LB1LE_1RE0LF_1LD1LF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1LD_0RB1RE_1LE0RF_1RD1RF_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_769_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LC0LD_1RE0LD_0LF0RA_1RA1LD_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_769_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LC0RD_1LA0LE_1LF0RD_1LA0LB_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_769_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LC1RD_1RA1LE_1RF0LE_0LD0RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
