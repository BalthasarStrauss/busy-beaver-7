(* SBC7_7379.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7379) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_7379_00 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RC0RD_1RE---_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LC0LD_1LE---_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7379_01 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LE0RE_0LF1RG_1RC1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RE0LE_0RF1LG_1LC1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7379_02 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_0LF1LB_0RG1LA_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_0RF1RB_0LG1RA_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7379_03 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_1RD0LF_0RG0LG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_1LD0RF_0LG0RG_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7379_04 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_1RD0RG_1LB0LF_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_1LD0LG_1RB0RF_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7379_05 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_0LF0RG_1LB1LF_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_0RF0LG_1RB1RF_0LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7379_06 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_0LF0RG_1LB1LF_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_0RF0LG_1RB1RF_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7379_07 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_0LF0RG_1LB1LF_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_0RF0LG_1RB1RF_1RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7379_08 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_0LF0RG_1LB1LF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_0RF0LG_1RB1RF_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_7379_09 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7379_10 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_1LF0RA_1LG0LF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_1RF0LA_1RG0RF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7379_11 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RF1LA_1LF0RC_1LB0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LF1RA_1RF0LC_1RB0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7379_12 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD0RB_1LG0LE_0RF---_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD0LB_1RG0RE_0LF---_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7379_13 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD0LG_0LE---_1RF0RB_0RG1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7379_14 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD0LG_0LE---_1RF1LC_0RG1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
