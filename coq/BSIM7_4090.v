(* BSIM7_4090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5938048451652 ops=30544511 p=8 *)
Lemma bsim_4090_00 : halts (TM_from_str "1RB1RE_0RC0RA_0LD1LD_1LA0RG_0RB1LF_0LB0LC_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30544527). vm_cast_no_check (eq_refl (Some true)). Qed.
