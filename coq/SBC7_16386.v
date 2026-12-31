(* SBC7_16386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16386_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0LE0LF_0RB1LF_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_16386_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_1LE1RA_0RD0LA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LA_1RE1LA_0LD0RA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16386_02 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RB_0LE---_1RA1LF_0LB1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LB_0RE---_1LA1RF_0RB1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16386_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RB_0RE---_0LA1LE_0LB1LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LB_0LE---_0RA1RE_0RB1RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16386_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RB_0RE0LE_0LA1LE_1LD1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LB_0LE0RE_0RA1RE_1RD1RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16386_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RA_1RE0LC_1LA0LB_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LA_1LE0RC_1RA0RB_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16386_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1RE0LC_1LA0LB_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LF_1LE0RC_1RA0RB_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16386_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1RE0LC_1LA1LB_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LF_1LE0RC_1RA1RB_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_08 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_0RF1LC_0RF1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_0LF1RC_0LF1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_09 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_10 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0RF0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0LF0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_11 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_1RA0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_1LA0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_12 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RB1RA_0LE1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LB1LA_0RE1RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_13 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16386_14 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LD_1RB1LC_0LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RD_1LB1RC_0RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
