(* BSIM7_1486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=508883883847 ops=2741791 p=12 *)
Lemma bsim_1486_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LC_0LE0RE_1RF1LC_1LC0RG_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2741807). vm_cast_no_check (eq_refl (Some true)). Qed.
