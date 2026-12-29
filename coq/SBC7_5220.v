(* SBC7_5220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_5220_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LA1RD_1LE0LB_0LF0LD_1LG0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5220_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LA1RD_1LE0LB_1LF0LD_0RD1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_5220_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LA1RD_1LE0LB_1LF0LD_1LG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5220_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LA1RD_1LE0LB_1LF0LD_1RE1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5220_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_0LF1RG_0LB0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_0RF1LG_0RB0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5220_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_1LF0LC_1LB0RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_1RF0RC_1RB0LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5220_06 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LF0RD_0RE1LA_1LC1RF_1RD1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_5220_07 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LF1RD_1LE0LB_1LF0LD_0RD1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5220_08 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LE0LF_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5220_09 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LE0LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5220_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LF---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5220_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LF0LB_1RB0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5220_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LF0LE_1RB0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5220_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LF1RC_1LA0LF_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5220_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE---_1LF1RD_1LA0LF_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
