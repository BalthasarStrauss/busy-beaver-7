(* SBC7_065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 65) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_065_00 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RC_1LE0RC_1RD0LF_1LB1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LC_1RE0LC_1LD0RF_1RB1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_065_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RE_1LE0RC_0RF0LF_1LB0LA_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LE_1RE0LC_0LF0RF_1RB0RA_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_065_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RG_1LE1LE_0LF0RF_1RA0LD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_065_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB0LB_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB0RB_1RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_04 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LC_1LF1LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_05 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RD_1LF1RF_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_06 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LC0LE_1LF0LE_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_065_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_1LE0LF_0LD1RD_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_1RE0RF_0RD1LD_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA1RF_0LG---_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_065_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE1RG_1RA0LF_0LC1LG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_065_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RF_0LE0LA_0RG0LF_1RA1LE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_065_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RF_0LE0RC_0RG0LF_1RA1LE_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_065_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RF_1LE0RB_1RD1RF_1RA0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD0LC_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_065_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD1RD_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
