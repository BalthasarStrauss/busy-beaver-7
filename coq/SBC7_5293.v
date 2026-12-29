(* SBC7_5293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5293_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_1RC1RE_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5293_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_1RE1LG_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_5293_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_1RE1RE_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5293_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_1RE1RF_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_5293_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB0LD_1LC1LG_0RF1RA_0LG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_5293_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB0LD_1LC1LG_1RF1RA_0LE1LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_5293_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB0LD_1LC1LG_1RF1RA_1RB1LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5293_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB0LD_1LE1LE_1LF0RA_1LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LB0RD_1RE1RE_1RF0LA_1RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5293_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB0LD_1LE1LE_1LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LB0RD_1RE1RE_1RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5293_09 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RB1LD_0LE---_1LF1RG_1LA0LF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LB1RD_0RE---_1RF1LG_1RA0RF_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5293_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF0LD_1RE1LF_0LF---_0RA1LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LF0RD_1LE1RF_0RF---_0LA1RG_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5293_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF0LD_1RE1LG_0LF---_0RA1LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LF0RD_1LE1RG_0RF---_0LA1RG_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5293_12 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF0LD_1RE1RE_0LF---_0RA1LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LF0RD_1LE1LE_0RF---_0LA1RG_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5293_13 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5293_14 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LG0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
