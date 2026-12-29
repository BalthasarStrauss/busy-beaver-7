(* SBC7_4551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4551_00 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4551_01 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD---_0RA0RE_1RF1LA_1RG0RF_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_4551_02 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD0RF_0RA0RE_0RF---_1RG0RC_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4551_03 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD0RF_0RA0RE_1RF---_1RG0RF_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4551_04 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD1RF_0RB1LE_0RB0RC_0RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4551_05 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD---_1LE0RE_0LF0RC_1RC1LA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD---_1RE0LE_0RF0LC_1LC1RA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_4551_06 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD---_1RE0RF_1LD1RB_0RD1RG_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4551_07 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0LF_1RE1LD_1LC0RC_1LA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0RF_1LE1RD_1RC0LC_1RA---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4551_08 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_0RE0LG_1LF1RF_0RB---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4551_09 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_0RE0LG_1LF1RF_0RB---_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4551_10 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_0RE0LG_1LF1RF_0RB---_0LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4551_11 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_0RE0LG_1LF1RF_0RB---_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4551_12 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1LA0RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1RA0LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4551_13 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1LA1LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1RA1RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4551_14 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1LC1LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1RC1RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
