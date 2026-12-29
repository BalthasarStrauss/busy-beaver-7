(* BSIM7_4766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104496147402 ops=58443144 p=12 *)
Lemma bsim_4766_00 : halts (TM_from_str "1RB1RE_0LC0RE_1RD1LC_1RF1LE_1RA0LD_1RG---_0LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58443160). vm_cast_no_check (eq_refl (Some true)). Qed.
