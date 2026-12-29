(* SBC7_638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_638_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RF1RA_1LG0RA_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_638_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LG_1RD1RF_1RB0RA_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_638_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LG_1RF1RA_0RA0LG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_638_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LG_1RF1RA_0RA0RA_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_638_04 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_0RD0RA_1RF0LG_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_638_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_0RD0RA_1RF0LG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_638_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_0RD0RA_1RG0LB_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_638_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_0RD0RA_1RG0LG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_638_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0RD_1RB1LE_0LF0RA_1LG1LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0LD_1LB1RE_0RF0LA_1RG1RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_638_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RE1LD_0LB0LG_1LB0RF_1LF1LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE1RD_0RB0RG_1RB0LF_1RF1RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_638_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0LE0RF_1LC1RB_0LG1RA_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_638_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0RE1LD_0LB1RG_0LF1RA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_638_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0RE1LD_0LB1RG_1RB1RA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_638_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0RE1LD_0LB1RG_1RB1RA_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_638_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0RE1LD_0LB1RG_1RB1RF_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
