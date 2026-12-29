(* SBC7_5519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5519_00 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF0RG_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF0LG_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5519_01 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF0RG_1LC1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF0LG_1RC1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5519_02 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF1RG_0LF1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF1LG_0RF1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5519_03 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF1RG_1LA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF1LG_1RA1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5519_04 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA0RD_1LB0LD_1RF1RG_1LC1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA0LD_1RB0RD_1LF1LG_1RC1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5519_05 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RC_---1LB_1RF0LC_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5519_06 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RC_---1LB_1RF1RF_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_5519_07 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LD0LC_1RE0LA_1LC0RF_1RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RD0RC_1LE0RA_1RC0LF_1LA0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_5519_08 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LD1LB_1RB0LG_0RF---_0RA1RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RD1RB_1LB0RG_0LF---_0LA1LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_5519_09 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LE0RD_1LE0RG_0LF1RA_1LA1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5519_10 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LF0RD_0RE0LC_1RC1RG_1LA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5519_11 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RE1LD_0LB1RA_0RF---_0RG1RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5519_12 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RE1LD_0LC1RG_1RF---_1LG1LA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5519_13 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RE1LD_1LB1RE_1LF0LG_---1RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1LE1RD_1RB1LE_1RF0RG_---1LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_5519_14 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RF1RD_0LE0RB_0RG0LF_1RA1LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.
