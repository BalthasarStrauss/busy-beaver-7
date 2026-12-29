(* SBC7_2382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2382_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD0RA_0LE1RG_1LB0LC_0RC1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2382_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1LE0RE_1RF0LC_1RD1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_2382_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1LD_0LE0RG_0RA1RE_1RD0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2382_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1LD_1LE0RA_1RD0RG_1RE---_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2382_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1RD_0LD1LE_0RA0RB_1RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_2382_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_0LE1LC_1LA0RD_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_0RE1RC_1RA0LD_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=1011 d1a=1 *)
Lemma sbc7_2382_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_0LE1LC_1LA0RF_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_0RE1RC_1RA0LF_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_2382_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_0LE1LC_1LA1LA_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_0RE1RC_1RA1RA_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_2382_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_0LE1LC_1RD1LA_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_0RE1RC_1LD1RA_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_2382_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_1LE1LC_0LA0LA_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_1RE1RC_0RA0RA_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_2382_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LB_1LE1LC_0LA1RC_0RG1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RB_1RE1RC_0RA1LC_0LG1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2382_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LC_1LF1LG_1LA0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RC_1RF1RG_1RA0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2382_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_0RG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_0LG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2382_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_0RG---_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_0LG---_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2382_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.
