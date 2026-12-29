(* SBC7_1910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1RE1RD_1RC0RG_1LA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1RE1RE_1RC0RG_1LA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1910_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LC_1RE1RA_0LC0RF_0RB0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LC_1RE1RA_1LD0RF_0RB0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LF_1RE0LC_1RC0RG_0RA1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LF_1RE0LC_1RC0RG_0RD1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1910_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LF_1RE1LF_1RC0RG_0RA1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=011110 d1a=- *)
Lemma sbc7_1910_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB0LD_1LE0RG_1LA1LF_0LE---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB0RD_1RE0LG_1RA1RF_0RE---_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_08 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LD_1LE0RG_1LA0LF_0LE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB1RD_1RE0LG_1RA0RF_0RE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_09 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LD_1LE0RG_1LA0LF_0LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB1RD_1RE0LG_1RA0RF_0RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_10 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LD_1LE0RG_1LA0LF_0LE---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB1RD_1RE0LG_1RA0RF_0RE---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_11 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LB_1LE0RG_1LA0LF_0LE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RB_1RE0LG_1RA0RF_0RE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LB_1LE0RG_1LA0LF_0LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RB_1RE0LG_1RA0RF_0RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1910_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LB_1LE0RG_1LA0LF_0LE---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RB_1RE0LG_1RA0RF_0RE---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1910_14 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RF_0LE0LC_1RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
