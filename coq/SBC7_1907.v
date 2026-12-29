(* SBC7_1907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1907_00 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_0LE0RA_0RG1RF_1LD---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1907_01 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1907_02 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1907_03 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1907_04 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1907_05 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RF_0LE---_0RG0LF_1RE1LG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1907_06 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD0LF_1RE0RA_1LA0RA_1LG1RF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1907_07 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RA_1LA0RA_1RA0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1907_08 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RA_1LA0RG_1RA0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1907_09 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RA_1LA1LG_1RA0LE_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1907_10 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RA_1LA1RG_1RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1907_11 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RG_1LA0RA_1RA0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1907_12 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE0RG_1LA0RG_1RA0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=011110 d1a=- *)
Lemma sbc7_1907_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD0LB_1LE0RG_1LA1LF_0LE---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD0RB_1RE0LG_1RA1RF_0RE---_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=011110 d1a=- *)
Lemma sbc7_1907_14 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD0RA_1LE0RG_1LA1LF_0LE---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD0LA_1RE0LG_1RA1RF_0RE---_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
