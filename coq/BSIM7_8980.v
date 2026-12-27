(* BSIM7_8980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=432132692645 ops=41293779 p=12 *)
Lemma bsim_8980_00 : halts (TM_from_str "1RB0LD_1RC0RE_1RD0RF_1LE1RG_1LB1LC_---1RA_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41293795). vm_cast_no_check (eq_refl (Some true)). Qed.
