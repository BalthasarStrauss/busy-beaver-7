(* BSIM7_3978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76148044073 ops=30903537 p=12 *)
Lemma bsim_3978_00 : halts (TM_from_str "1RB1LA_1LC1RG_0RF1LD_0LE0RC_1RF1LD_1LA1RE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30903553). vm_cast_no_check (eq_refl (Some true)). Qed.
