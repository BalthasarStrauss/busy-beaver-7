(* SBC7_10149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10149_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RG0RD_0RE---_1RF0RB_1LA1RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10149_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RG1RD_1LE---_1RF0RB_1LA1RC_0LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10149_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0LE0LC_1LC0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_0RE0RC_1RC0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10149_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0LE0LF_1LC0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_0RE0RF_1RC0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LD0RD_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0RA_1RF---_1LA0RD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0RA_1RF---_1LC0RD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB1LG_1RF---_1LC0RD_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_10149_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0LC1LE_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0LD_0RC1RE_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_10149_09 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0LC1RB_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0LD_0RC1LB_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10149_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0LE0LC_1LC0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0LD_0RE0RC_1RC0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10149_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0LE0LF_1LC0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0LD_0RE0RF_1RC0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB---_1RF1RC_0LE1RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB---_1RF1RC_0LE1RB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10149_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB---_1RF1RC_0RB1RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
