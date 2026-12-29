(* BSIM7_13717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25249964251534 ops=20443700 p=12 *)
Lemma bsim_13717_00 : halts (TM_from_str "1RB---_0RC1RB_1RD1RG_1LE0LD_1RF1LD_0LG1RE_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443716). vm_cast_no_check (eq_refl (Some true)). Qed.
